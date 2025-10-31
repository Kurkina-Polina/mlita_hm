import subprocess
import os

def run_files(num_vars, num_clauses):
    for i in range(1, 10):
        # Форматируем номер с ведущими нулями
        filename = f"uf{num_vars}-{num_clauses}/uf{num_vars}-{i:02d}.cnf"

        # Проверяем существует ли файл
        if os.path.exists(filename):
            print(f"Running: ./main {filename}")
            subprocess.run(["./main", filename])
        else:
            print(f"File {filename} not found, skipping...")
    for i in range(10, 100):
        # Форматируем номер с ведущими нулями
        filename = f"uf20-91/uf20-{i:03d}.cnf"

        # Проверяем существует ли файл
        if os.path.exists(filename):
            print(f"Running: ./main {filename}")
            subprocess.run(["./main", filename])
        else:
            print(f"File {filename} not found, skipping...")

num_vars = [20, 50, 75, 100, 125, 150, 175, 200, 225, 250]
num_clauses = [91, 218,325, 430, 538, 645, 753, 860, 960, 1065]
for i in range(len(nam_vars)):
    run_files(num_vars[i], num_clauses[i])